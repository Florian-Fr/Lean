import RandomThresholds.AtlasAllocationEntropy
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open PlanarEnumeration Pruning

def LabelPattern.fixedIndex {Q W : ℕ} (p : LabelPattern Q W) : p.fixed ≃ Fin W :=
  (Fintype.equivFin _).trans (finCongr p.fixed_card)

def LocalLabelDecode {Q W n : ℕ} (p : LabelPattern Q W) (l : Fin W→Fin n) : Fin Q→Fin n :=
  fun i => l (p.fixedIndex ⟨p.val i,p.property.1 i⟩)

def ExactLabeling.distinctLabels {Q W n : ℕ} (f : ExactLabeling Q W n) : Fin W→Fin n :=
  fun i => f.val (f.pattern.fixedIndex.symm i).val

theorem ExactLabeling.decode_distinctLabels {Q W n : ℕ} (f : ExactLabeling Q W n) :
    LocalLabelDecode f.pattern f.distinctLabels=f.val := by
  funext i
  change f.val (f.pattern.fixedIndex.symm (f.pattern.fixedIndex _)).val=f.val i
  exact (congrArg (fun x : f.pattern.fixed => f.val x.val)
    (f.pattern.fixedIndex.symm_apply_apply ⟨f.pattern.val i,f.pattern.property.1 i⟩)).trans (f.first_value i)

theorem ExactLabeling.distinctLabels_image {Q W n : ℕ} (f : ExactLabeling Q W n) :
    univ.image f.distinctLabels=univ.image f.val := by
  ext v
  constructor
  · intro hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨(f.pattern.fixedIndex.symm i).val,mem_univ _,rfl⟩
  · intro hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    have H := congrFun f.decode_distinctLabels i
    exact mem_image.mpr ⟨f.pattern.fixedIndex ⟨f.pattern.val i,f.pattern.property.1 i⟩,mem_univ _,H⟩

/-- A local chart carries only the sparse representative identification
pattern, not its actual n-valued labels. They are supplied later through
a global flattened list of distinct local representatives. -/
abbrev LocalMarkedAtlas (m extra W R : ℕ) (q J b : Fin m→ℕ) :=
  (∀ i,MarkedClass (Fin (q i)) (J i) × TriangleErasures (q i) (b i)) ×
    LabelPattern ((∑ i,q i)+extra) W × TriangleErasures ((∑ i,q i)+extra) R

abbrev LocalOrdinaryAtlas (m extra W R : ℕ) (q b : Fin m→ℕ) :=
  (∀ i,RootedSphereClass (Fin (q i)) × TriangleErasures (q i) (b i)) ×
    LabelPattern ((∑ i,q i)+extra) W × TriangleErasures ((∑ i,q i)+extra) R

def localMarkedAtlasTriangles {m extra W n R : ℕ} {q J b : Fin m→ℕ}
    (A : LocalMarkedAtlas m extra W R q J b) (l : Fin W→Fin n) : Finset (Finset (Fin n)) :=
  let labels := LocalLabelDecode A.2.1 l
  (univ.biUnion fun i : Fin m =>
    (chartTriangles (A.1 i).1 \ ((A.1 i).2.val.image Subtype.val)).image
      (fun f => f.image (fun v => labels (atlasRoleIndex m extra q (.inl ⟨i,v⟩))))) ∪
  (A.2.2.val.image (fun f => f.val.image labels))

def localOrdinaryAtlasTriangles {m extra W n R : ℕ} {q b : Fin m→ℕ}
    (A : LocalOrdinaryAtlas m extra W R q b) (l : Fin W→Fin n) : Finset (Finset (Fin n)) :=
  let labels := LocalLabelDecode A.2.1 l
  (univ.biUnion fun i : Fin m =>
    (ordinaryChartTriangles (A.1 i).1 \ ((A.1 i).2.val.image Subtype.val)).image
      (fun f => f.image (fun v => labels (atlasRoleIndex m extra q (.inl ⟨i,v⟩))))) ∪
  (A.2.2.val.image (fun f => f.val.image labels))

def MarkedSheetAtlas.localCode {m extra W n R : ℕ} {q J b : Fin m→ℕ}
    (A : MarkedSheetAtlas m extra W n R q J b) : LocalMarkedAtlas m extra W R q J b :=
  (A.1,A.2.1.pattern,A.2.2)
def OrdinarySheetAtlas.localCode {m extra W n R : ℕ} {q b : Fin m→ℕ}
    (A : OrdinarySheetAtlas m extra W n R q b) : LocalOrdinaryAtlas m extra W R q b :=
  (A.1,A.2.1.pattern,A.2.2)

theorem MarkedSheetAtlas.localCode_decode {m extra W n R : ℕ} {q J b : Fin m→ℕ}
    (A : MarkedSheetAtlas m extra W n R q J b) :
    localMarkedAtlasTriangles A.localCode A.2.1.distinctLabels=markedAtlasTriangles A := by
  unfold localMarkedAtlasTriangles markedAtlasTriangles
  dsimp only [MarkedSheetAtlas.localCode]
  rw [A.2.1.decode_distinctLabels]

theorem OrdinarySheetAtlas.localCode_decode {m extra W n R : ℕ} {q b : Fin m→ℕ}
    (A : OrdinarySheetAtlas m extra W n R q b) :
    localOrdinaryAtlasTriangles A.localCode A.2.1.distinctLabels=ordinaryAtlasTriangles A := by
  unfold localOrdinaryAtlasTriangles ordinaryAtlasTriangles
  dsimp only [OrdinarySheetAtlas.localCode]
  rw [A.2.1.decode_distinctLabels]

/-- Exact finite local marked chart code count, with no factor n^W.
The actual labels are encoded only once in the global merger ledger. -/
theorem localMarkedAtlas_count {t ν : ℝ} (ht : 0<t) (ht' : t<1/2)
    (hν : ν=(fuseZ t)⁻¹) (hν1 : 1≤ν)
    (m extra W R : ℕ) (q J b : Fin m→ℕ) :
    let Q := (∑ i,q i)+extra
    (Nat.card (LocalMarkedAtlas m extra W R q J b):ℝ) ≤
      ((Q:ℝ)^2+1)^(Q-W)*ν^Q*
        (100*((Q:ℝ)+2)^18)^(∑ i,J i)*((Q:ℝ)+2)^(3*((∑ i,b i)+R)) := by
  dsimp only
  let Q := (∑ i,q i)+extra
  let A := fun i : Fin m => MarkedClass (Fin (q i)) (J i) × TriangleErasures (q i) (b i)
  letI (i : Fin m) : Finite (RootedSphereClass (Fin (q i))) := finiteRootedSphereClass _
  letI (i : Fin m) : Fintype (A i) := Fintype.ofFinite _
  have hq (i : Fin m) : q i≤Q := by
    have h := single_le_sum (f:=q) (fun _ _ => Nat.zero_le _) (mem_univ i)
    dsimp [Q]; omega
  have hlocal (i : Fin m) : (Fintype.card (A i):ℝ) ≤
      ν^(q i)*(100*((Q:ℝ)+2)^18)^(J i)*((Q:ℝ)+2)^(3*b i) := by
    rw [← Nat.card_eq_fintype_card]
    change (Nat.card (MarkedClass (Fin (q i)) (J i) × TriangleErasures (q i) (b i)):ℝ)≤_
    rw [Nat.card_prod,Nat.cast_mul]
    exact mul_le_mul (actualMarkedClass_uniform_bound ht ht' hν hν1 _ _ _ (hq i))
      (triangleErasures_bound _ _ _ (hq i)) (Nat.cast_nonneg _) (by positivity)
  have hProd : (Nat.card (∀ i,A i):ℝ) ≤
      ν^Q*(100*((Q:ℝ)+2)^18)^(∑ i,J i)*((Q:ℝ)+2)^(3*(∑ i,b i)) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_pi,Nat.cast_prod]
    calc
      _ ≤ ∏ i : Fin m,ν^(q i)*(100*((Q:ℝ)+2)^18)^(J i)*((Q:ℝ)+2)^(3*b i) :=
        prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hlocal i)
      _ = ν^(∑ i,q i)*(100*((Q:ℝ)+2)^18)^(∑ i,J i)*((Q:ℝ)+2)^(3*(∑ i,b i)) := by
        rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,
          prod_pow_eq_pow_sum,← Finset.mul_sum]
      _ ≤ _ := by gcongr; exact Nat.le_add_right _ _
  have hlabel : ((Nat.card (LabelPattern Q W)):ℝ)≤((Q:ℝ)^2+1)^(Q-W) := by
    have H := labelPattern_card_le Q W
    rw [← Nat.card_eq_fintype_card] at H
    rw [pow_two]
    exact_mod_cast H
  change (Nat.card ((∀ i,A i) × LabelPattern Q W × TriangleErasures Q R):ℝ)≤_
  rw [Nat.card_prod,Nat.card_prod,Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ (ν^Q*(100*((Q:ℝ)+2)^18)^(∑ i,J i)*((Q:ℝ)+2)^(3*(∑ i,b i)))*
      (((Q:ℝ)^2+1)^(Q-W)*((Q:ℝ)+2)^(3*R)) := by
        gcongr
        exact triangleErasures_bound _ _ _ le_rfl
    _ = _ := by rw [Nat.mul_add,pow_add]; ring

theorem localOrdinaryAtlas_count (m extra W R : ℕ) (q b : Fin m→ℕ) (hq3 : ∀ i,3≤q i) :
    let Q := (∑ i,q i)+extra
    (Nat.card (LocalOrdinaryAtlas m extra W R q b):ℝ)≤
      ((Q:ℝ)^2+1)^(Q-W)*(256/27:ℝ)^Q*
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
  have hlabel : ((Nat.card (LabelPattern Q W)):ℝ)≤((Q:ℝ)^2+1)^(Q-W) := by
    have H := labelPattern_card_le Q W
    rw [← Nat.card_eq_fintype_card] at H
    rw [pow_two]
    exact_mod_cast H
  change (Nat.card ((∀ i,A i) × LabelPattern Q W × TriangleErasures Q R):ℝ)≤_
  rw [Nat.card_prod,Nat.card_prod,Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ ((256/27:ℝ)^Q*((Q:ℝ)+2)^(3*(∑ i,b i)))*
      (((Q:ℝ)^2+1)^(Q-W)*((Q:ℝ)+2)^(3*R)) := by
        gcongr
        exact triangleErasures_bound _ _ _ le_rfl
    _ = _ := by rw [Nat.mul_add,pow_add]; ring

end RandomThresholds
