import RandomThresholds.SheetAtlasEntropy
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open PlanarEnumeration

/-- The LM chart needs ordinary rooted sphere catalogues, not irreducibility
or a clean-leaf restriction; all original lost triangles/digons are retained. -/
abbrev OrdinarySheetAtlas (m extra W n R : ℕ) (q b : Fin m→ℕ) :=
  (∀ i,RootedSphereClass (Fin (q i)) × TriangleErasures (q i) (b i)) ×
    ExactLabeling ((∑ i,q i)+extra) W n ×
      TriangleErasures ((∑ i,q i)+extra) R

def ordinaryChartTriangles {q : ℕ} (C : RootedSphereClass (Fin q)) :
    Finset (Finset (Fin q)) :=
  univ.filter (fun f => f∈C.out.rooted.sphere ∧ f.card=3)

def ordinaryAtlasTriangles {m extra W n R : ℕ} {q b : Fin m→ℕ}
    (A : OrdinarySheetAtlas m extra W n R q b) : Finset (Finset (Fin n)) :=
  (univ.biUnion fun i : Fin m =>
    (ordinaryChartTriangles (A.1 i).1 \ ((A.1 i).2.val.image Subtype.val)).image
      (fun f => f.image (fun v => A.2.1.val (atlasRoleIndex m extra q (.inl ⟨i,v⟩))))) ∪
  (A.2.2.val.image (fun f => f.val.image A.2.1.val))

/-- Ordinary triangulation leading base is exactly 256/27, with all label
identification and deleted face overhead charged polynomially. -/
theorem ordinarySheetAtlas_count (m extra W n R : ℕ) (q b : Fin m→ℕ) (hq3 : ∀ i,3≤q i) :
    let Q := (∑ i,q i)+extra
    (Nat.card (OrdinarySheetAtlas m extra W n R q b):ℝ)≤
      (n:ℝ)^W*((Q:ℝ)^2+1)^(Q-W)*(256/27:ℝ)^Q*
        ((Q:ℝ)+2)^(3*((∑ i,b i)+R)) := by
  dsimp only
  let Q := (∑ i,q i)+extra
  let A := fun i : Fin m => RootedSphereClass (Fin (q i)) × TriangleErasures (q i) (b i)
  letI (i : Fin m) : Finite (RootedSphereClass (Fin (q i))) := finiteRootedSphereClass _
  letI (i : Fin m) : Fintype (A i) := Fintype.ofFinite _
  have hq (i : Fin m) : q i≤Q := by
    have h := single_le_sum (f:=q) (fun _ _ => Nat.zero_le _) (mem_univ i)
    dsimp [Q]; omega
  have hSphere (i : Fin m) : (Nat.card (RootedSphereClass (Fin (q i))):ℝ) ≤ (256/27:ℝ)^(q i) := by
    have H := ActualOrdinaryEntropy.rooted_sphere_count_bound (V:=Fin (q i)) (by simpa using hq3 i)
    simp only [Nat.card_fin] at H
    calc
      _ ≤ (32/27:ℝ)*(256/27)^(q i-3) := H
      _ ≤ (256/27:ℝ)^3*(256/27)^(q i-3) := by gcongr; norm_num
      _ = _ := by rw [← pow_add,show 3+(q i-3)=q i by have := hq3 i; omega]
  have hlocal (i : Fin m) : (Fintype.card (A i):ℝ) ≤
      (256/27:ℝ)^(q i)*((Q:ℝ)+2)^(3*b i) := by
    rw [← Nat.card_eq_fintype_card]
    change (Nat.card (RootedSphereClass (Fin (q i)) × TriangleErasures (q i) (b i)):ℝ)≤_
    rw [Nat.card_prod,Nat.cast_mul]
    exact mul_le_mul (hSphere i) (triangleErasures_bound _ _ _ (hq i))
      (Nat.cast_nonneg _) (by positivity)
  have hProd : (Nat.card (∀ i,A i):ℝ) ≤
      (256/27:ℝ)^Q*((Q:ℝ)+2)^(3*(∑ i,b i)) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_pi,Nat.cast_prod]
    calc
      _ ≤ ∏ i : Fin m,(256/27:ℝ)^(q i)*((Q:ℝ)+2)^(3*b i) :=
        prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hlocal i)
      _ = (256/27:ℝ)^(∑ i,q i)*((Q:ℝ)+2)^(3*(∑ i,b i)) := by
        rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,← Finset.mul_sum]
      _ ≤ _ := by gcongr; norm_num; exact Nat.le_add_right _ _
  have hlabel : ((Nat.card (ExactLabeling Q W n)):ℝ)≤(n:ℝ)^W*((Q:ℝ)^2+1)^(Q-W) := by
    have H := exactLabeling_card_bound Q W n
    rw [← Nat.card_eq_fintype_card] at H
    rw [pow_two]
    exact_mod_cast H
  change (Nat.card ((∀ i,A i) × ExactLabeling Q W n × TriangleErasures Q R):ℝ)≤_
  rw [Nat.card_prod,Nat.card_prod,Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ ((256/27:ℝ)^Q*((Q:ℝ)+2)^(3*(∑ i,b i)))*
      ((n:ℝ)^W*((Q:ℝ)^2+1)^(Q-W)*((Q:ℝ)+2)^(3*R)) := by
        gcongr
        exact triangleErasures_bound _ _ _ le_rfl
    _ = _ := by rw [Nat.mul_add,pow_add]; ring

end RandomThresholds
