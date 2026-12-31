import RandomThresholds.AtlasReconstruction
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open PlanarEnumeration Pruning

/-- Actual allocation of role counts, marks, and erasures among a fixed
number of sheet charts. The total number of role slots is Q, including
extra roles. -/
def AtlasAllocation (m Q J B extra : ℕ) :=
  {a : (Fin m→Fin (Q+1)) × (Fin m→Fin (J+1)) × (Fin m→Fin (B+1)) //
    (∑ i,(a.1 i).val)+extra=Q ∧
      (∑ i,(a.2.1 i).val)≤J ∧ (∑ i,(a.2.2 i).val)≤B}

instance (m Q J B extra : ℕ) : Fintype (AtlasAllocation m Q J B extra) := by
  unfold AtlasAllocation
  infer_instance

def AtlasAllocation.q {m Q J B extra : ℕ} (a : AtlasAllocation m Q J B extra) :
    Fin m→ℕ := fun i => (a.val.1 i).val
def AtlasAllocation.j {m Q J B extra : ℕ} (a : AtlasAllocation m Q J B extra) :
    Fin m→ℕ := fun i => (a.val.2.1 i).val
def AtlasAllocation.b {m Q J B extra : ℕ} (a : AtlasAllocation m Q J B extra) :
    Fin m→ℕ := fun i => (a.val.2.2 i).val

theorem atlasAllocation_card_bound (m Q J B extra : ℕ) :
    Fintype.card (AtlasAllocation m Q J B extra) ≤ ((Q+1)*(J+1)*(B+1))^m := by
  have H := Nat.card_le_card_of_injective Subtype.val
    (show Function.Injective (Subtype.val : AtlasAllocation m Q J B extra → _) from Subtype.val_injective)
  change Nat.card (AtlasAllocation m Q J B extra) ≤ Nat.card ((Fin m→Fin (Q+1)) × (Fin m→Fin (J+1)) × (Fin m→Fin (B+1))) at H
  rw [Nat.card_eq_fintype_card (α:=AtlasAllocation m Q J B extra),Nat.card_eq_fintype_card] at H
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at H
  simpa [mul_pow,mul_assoc] using H

/-- Actual chart arrays give an allocation without ever paying a
permutation factor on the original labels. -/
def makeAtlasAllocation {m Q J B extra : ℕ} (q j b : Fin m→ℕ)
    (hq : (∑ i,q i)+extra=Q) (hj : (∑ i,j i)≤J) (hb : (∑ i,b i)≤B) :
    AtlasAllocation m Q J B extra := by
  have hq' (i : Fin m) : q i<Q+1 := by
    have H := single_le_sum (f:=q) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have hj' (i : Fin m) : j i<J+1 := by
    have H := single_le_sum (f:=j) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have hb' (i : Fin m) : b i<B+1 := by
    have H := single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  exact ⟨(fun i => ⟨q i,hq' i⟩,fun i => ⟨j i,hj' i⟩,fun i => ⟨b i,hb' i⟩),hq,hj,hb⟩

abbrev AllocatedMarkedAtlas (m extra W n R Q J B : ℕ) :=
  Σ a : AtlasAllocation m Q J B extra,MarkedSheetAtlas m extra W n R a.q a.j a.b

abbrev AllocatedOrdinaryAtlas (m extra W n R Q B : ℕ) :=
  Σ a : {a : AtlasAllocation m Q 0 B extra // ∀ i,3≤a.q i},
    OrdinarySheetAtlas m extra W n R a.val.q a.val.b

def allocatedMarkedTests {m extra W n R Q J B : ℕ}
    (A : AllocatedMarkedAtlas m extra W n R Q J B) :=
  markedAtlasTriangles A.2

def allocatedOrdinaryTests {m extra W n R Q B : ℕ}
    (A : AllocatedOrdinaryAtlas m extra W n R Q B) :=
  ordinaryAtlasTriangles A.2

/-- Exact leading base, with only polynomial cost per chart, mark and
duplicate-label/lost-cell slot. -/
theorem allocatedMarkedAtlas_count {t ν : ℝ} (ht : 0<t) (ht' : t<1/2)
    (hν : ν=(fuseZ t)⁻¹) (hν1 : 1≤ν) (m extra W n R Q J B : ℕ) :
    (Nat.card (AllocatedMarkedAtlas m extra W n R Q J B):ℝ)≤
      (((Q+1:ℕ):ℝ)*((J+1:ℕ):ℝ)*((B+1:ℕ):ℝ))^m *
      ((n:ℝ)^W*((Q:ℝ)^2+1)^(Q-W)*ν^Q*
        (100*((Q:ℝ)+2)^18)^J*((Q:ℝ)+2)^(3*(B+R))) := by
  let K := AtlasAllocation m Q J B extra
  let F := fun a : K => MarkedSheetAtlas m extra W n R a.q a.j a.b
  letI (a : K) (i : Fin m) : Finite (RootedSphereClass (Fin (a.q i))) := finiteRootedSphereClass _
  letI (a : K) : Fintype (F a) := Fintype.ofFinite _
  let X := (n:ℝ)^W*((Q:ℝ)^2+1)^(Q-W)*ν^Q*(100*((Q:ℝ)+2)^18)^J*((Q:ℝ)+2)^(3*(B+R))
  have hX : 0≤X := by dsimp [X]; positivity
  have hlocal (a : K) : (Fintype.card (F a):ℝ)≤X := by
    rw [← Nat.card_eq_fintype_card]
    have H := markedSheetAtlas_count ht ht' hν hν1 m extra W n R a.q a.j a.b
    have he : (∑ i,a.q i)+extra=Q := a.property.1
    have hj : (∑ i,a.j i)≤J := a.property.2.1
    have hb : (∑ i,a.b i)≤B := a.property.2.2
    rw [he] at H
    refine H.trans ?_
    dsimp [X]
    have hQ : (1:ℝ)≤(Q:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) Q]
    have hbase : (1:ℝ)≤100*((Q:ℝ)+2)^18 :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hQ)
    gcongr
  have hK := atlasAllocation_card_bound m Q J B extra
  change (Nat.card (Σ a : K,F a):ℝ)≤_
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]
  calc
    _ ≤ ∑ _a : K,X := sum_le_sum fun a _ => hlocal a
    _ = (Fintype.card K:ℝ)*X := by simp [nsmul_eq_mul]
    _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ hX; exact_mod_cast hK

/-- LM ordinary atlas has no mark-allocation cost or clean-leaf assumption. -/
theorem allocatedOrdinaryAtlas_count (m extra W n R Q B : ℕ) :
    (Nat.card (AllocatedOrdinaryAtlas m extra W n R Q B):ℝ)≤
      (((Q+1:ℕ):ℝ)*((B+1:ℕ):ℝ))^m*
      ((n:ℝ)^W*((Q:ℝ)^2+1)^(Q-W)*(256/27:ℝ)^Q*((Q:ℝ)+2)^(3*(B+R))) := by
  let K := {a : AtlasAllocation m Q 0 B extra // ∀ i,3≤a.q i}
  let F := fun a : K => OrdinarySheetAtlas m extra W n R a.val.q a.val.b
  letI (a : K) (i : Fin m) : Finite (RootedSphereClass (Fin (a.val.q i))) := finiteRootedSphereClass _
  letI (a : K) : Fintype (F a) := Fintype.ofFinite _
  let X := (n:ℝ)^W*((Q:ℝ)^2+1)^(Q-W)*(256/27:ℝ)^Q*((Q:ℝ)+2)^(3*(B+R))
  have hX : 0≤X := by dsimp [X]; positivity
  have hlocal (a : K) : (Fintype.card (F a):ℝ)≤X := by
    rw [← Nat.card_eq_fintype_card]
    have H := ordinarySheetAtlas_count m extra W n R a.val.q a.val.b a.property
    have he : (∑ i,a.val.q i)+extra=Q := a.val.property.1
    have hb : (∑ i,a.val.b i)≤B := a.val.property.2.2
    rw [he] at H
    refine H.trans ?_
    dsimp [X]
    have hQ : (1:ℝ)≤(Q:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) Q]
    gcongr
  have hK0 := Fintype.card_le_of_injective Subtype.val
    (show Function.Injective (Subtype.val : K→AtlasAllocation m Q 0 B extra) from Subtype.val_injective)
  have hK := hK0.trans (atlasAllocation_card_bound m Q 0 B extra)
  change (Nat.card (Σ a : K,F a):ℝ)≤_
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]
  calc
    _ ≤ ∑ _a : K,X := sum_le_sum fun a _ => hlocal a
    _ = (Fintype.card K:ℝ)*X := by simp [nsmul_eq_mul]
    _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ hX; exact_mod_cast (by simpa using hK : Fintype.card K ≤ ((Q+1)*(B+1))^m)

end RandomThresholds
