module

public import FewVertices.SevenVertexDefs
public import FewVertices.InscribedRealization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The nonpolytopal seven-vertex complex of Remark 11

Two independent affine dependences on the seven labelled points give a planar
Gale diagram. A supporting functional for a tetrahedron gives a strictly
positive dependence on its complementary triple. These dependences force the
three terms in one Grassmann–Plücker relation to have the same sign, so every
minor of the diagram vanishes. This contradicts the choice of the two dependences.
-/

noncomputable section
namespace FewVertices

open Finset

private def SameRay (x y : ℝ) : Prop := ∃ c > 0, x = c*y

private lemma SameRay.refl (x : ℝ) : SameRay x x := ⟨1, one_pos, (one_mul x).symm⟩

private lemma SameRay.trans {x y z : ℝ} (h : SameRay x y) (h' : SameRay y z) : SameRay x z := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  exact ⟨a*b,mul_pos ha hb,(mul_assoc ..).symm⟩

private lemma SameRay.symm {x y : ℝ} (h : SameRay x y) : SameRay y x := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a⁻¹,inv_pos.mpr ha,by field_simp⟩

private lemma SameRay.neg {x y : ℝ} (h : SameRay x y) : SameRay (-x) (-y) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a,ha,(mul_neg ..).symm⟩

private lemma SameRay.reverseNeg {x y : ℝ} (h : SameRay x (-y)) : SameRay y (-x) := by
  simpa using h.symm.neg

private lemma SameRay.zero {x y : ℝ} (h : SameRay x y) (hy : y = 0) : x = 0 := by
  obtain ⟨a,_,rfl⟩ := h
  simp [hy]

private def MinorRelation (D : Fin 7 → Fin 7 → ℝ) (a b c : Fin 7) : Prop :=
  ∃ α > 0, ∃ β > 0, ∃ γ > 0, ∀ j, α*D a j + β*D b j + γ*D c j = 0

private lemma MinorRelation.rays {D : Fin 7 → Fin 7 → ℝ} {a b c : Fin 7}
    (h : MinorRelation D a b c) (diag : ∀ i, D i i = 0) (skew : ∀ i j, D i j = -D j i) :
    SameRay (D b c) (D a b) ∧ SameRay (D a c) (-D a b) := by
  obtain ⟨α,hα,β,hβ,γ,hγ,eq⟩ := h
  have eb := eq b
  rw [diag,skew c b] at eb
  have ea := eq a
  rw [diag,skew b a,skew c a] at ea
  constructor
  · refine ⟨α/γ,div_pos hα hγ,?_⟩
    field_simp
    linear_combination -eb
  · refine ⟨β/γ,div_pos hβ hγ,?_⟩
    field_simp
    linear_combination -ea

private lemma MinorRelation.third_zero {D : Fin 7 → Fin 7 → ℝ} {a b c j : Fin 7}
    (h : MinorRelation D a b c) (ha : D a j = 0) (hb : D b j = 0) : D c j = 0 := by
  obtain ⟨α,_,β,_,γ,hγ,eq⟩ := h
  simpa [ha,hb,hγ.ne'] using eq j

private lemma MinorRelation.second_zero {D : Fin 7 → Fin 7 → ℝ} {a b c j : Fin 7}
    (h : MinorRelation D a b c) (ha : D a j = 0) (hc : D c j = 0) : D b j = 0 := by
  obtain ⟨α,_,β,hβ,γ,_,eq⟩ := h
  simpa [ha,hc,hβ.ne'] using eq j

/-- Vanishing of the minors forced by the complementary triples of Remark 11. -/
private theorem minor_obstruction (D : Fin 7 → Fin 7 → ℝ)
    (diag : ∀ i, D i i = 0) (skew : ∀ i j, D i j = -D j i)
    (plucker : D 0 1 * D 3 5 - D 0 3 * D 1 5 + D 0 5 * D 1 3 = 0)
    (h : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
      ({a,b,c} : Finset (Fin 7))ᶜ ∈ remark11Facets → MinorRelation D a b c) :
    ∀ i j, D i j = 0 := by
  have t056 := h 0 5 6 (by decide) (by decide) (by decide) (by decide)
  have h056 := t056.rays diag skew
  have t012 := h 0 1 2 (by decide) (by decide) (by decide) (by decide)
  have h012 := t012.rays diag skew
  have t034 := h 0 3 4 (by decide) (by decide) (by decide) (by decide)
  have h034 := t034.rays diag skew
  have t156 := h 1 5 6 (by decide) (by decide) (by decide) (by decide)
  have h156 := t156.rays diag skew
  have t126 := h 1 2 6 (by decide) (by decide) (by decide) (by decide)
  have h126 := t126.rays diag skew
  have t123 := h 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have h123 := t123.rays diag skew
  have t234 := h 2 3 4 (by decide) (by decide) (by decide) (by decide)
  have h234 := t234.rays diag skew
  have t345 := h 3 4 5 (by decide) (by decide) (by decide) (by decide)
  have h345 := t345.rays diag skew
  have t246 := h 2 4 6 (by decide) (by decide) (by decide) (by decide)
  have h246 := t246.rays diag skew
  have t135 := h 1 3 5 (by decide) (by decide) (by decide) (by decide)
  have h135 := t135.rays diag skew
  have r01 := SameRay.refl (D 0 1)
  have r12 : SameRay (D 1 2) (D 0 1) := h012.1.trans r01
  have r02 : SameRay (D 0 2) (-D 0 1) := h012.2.trans r01.neg
  have r26 : SameRay (D 2 6) (D 0 1) := h126.1.trans r12
  have r16 : SameRay (D 1 6) (-D 0 1) := h126.2.trans r12.neg
  have r23 : SameRay (D 2 3) (D 0 1) := h123.1.trans r12
  have r13 : SameRay (D 1 3) (-D 0 1) := h123.2.trans r12.neg
  have r24 : SameRay (D 2 4) (-D 0 1) := h246.2.reverseNeg.trans r26.neg
  have r15 : SameRay (D 1 5) (D 0 1) := by simpa using h156.2.reverseNeg.trans r16.neg
  have r34 : SameRay (D 3 4) (D 0 1) := h234.1.trans r23
  have r35 : SameRay (D 3 5) (-D 0 1) := h135.1.trans r13
  have r46 : SameRay (D 4 6) (-D 0 1) := h246.1.trans r24
  have r56 : SameRay (D 5 6) (D 0 1) := h156.1.trans r15
  have r03 : SameRay (D 0 3) (D 0 1) := h034.1.symm.trans r34
  have r45 : SameRay (D 4 5) (D 0 1) := h345.1.trans r34
  have r05 : SameRay (D 0 5) (D 0 1) := h056.1.symm.trans r56
  have r04 : SameRay (D 0 4) (-D 0 1) := h034.2.trans r03.neg
  have r06 : SameRay (D 0 6) (-D 0 1) := h056.2.trans r05.neg
  have d01 : D 0 1 = 0 := by
    obtain ⟨a,ha,e03⟩ := r03
    obtain ⟨b,hb,e05⟩ := r05
    obtain ⟨c,hc,e15⟩ := r15
    obtain ⟨d,hd,e13⟩ := r13
    obtain ⟨e,he,e35⟩ := r35
    rw [e03,e05,e15,e13,e35] at plucker
    have eq : (e + a*c + b*d) * (D 0 1)^2 = 0 := by linear_combination -plucker
    exact (sq_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_left (by positivity)))
  have d02 : D 0 2 = 0 := r02.zero (by simp [d01])
  have d03 : D 0 3 = 0 := r03.zero d01
  have d04 : D 0 4 = 0 := r04.zero (by simp [d01])
  have d05 : D 0 5 = 0 := r05.zero d01
  have d06 : D 0 6 = 0 := r06.zero (by simp [d01])
  have d12 : D 1 2 = 0 := r12.zero d01
  have d13 : D 1 3 = 0 := r13.zero (by simp [d01])
  have d15 : D 1 5 = 0 := r15.zero d01
  have d16 : D 1 6 = 0 := r16.zero (by simp [d01])
  have d23 : D 2 3 = 0 := r23.zero d01
  have d24 : D 2 4 = 0 := r24.zero (by simp [d01])
  have d26 : D 2 6 = 0 := r26.zero d01
  have d34 : D 3 4 = 0 := r34.zero d01
  have d35 : D 3 5 = 0 := r35.zero (by simp [d01])
  have d45 : D 4 5 = 0 := r45.zero d01
  have d46 : D 4 6 = 0 := r46.zero (by simp [d01])
  have d56 : D 5 6 = 0 := r56.zero d01
  have flip {i j} (hij : D i j = 0) : D j i = 0 := by rw [skew j i,hij,neg_zero]
  have d14 := flip (t034.third_zero d01 (flip d13))
  have d25 := flip (t056.second_zero d02 (flip d26))
  have d36 := flip (t056.third_zero d03 (flip d35))
  have upper (i j : Fin 7) (hij : i < j) : D i j = 0 := by
    fin_cases i <;> fin_cases j <;> first | assumption | exact (not_lt_of_ge (by decide) hij).elim
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact upper i j hij
  · exact diag _
  · exact flip (upper j i hji)

private abbrev Weight := Fin 7 → ℝ

private def moments (p : Fin 7 → Point 4) : Weight →ₗ[ℝ] ℝ × Point 4 :=
  ∑ i : Fin 7, (LinearMap.proj i).smulRight ((1:ℝ),p i)

private lemma moments_apply (p : Fin 7 → Point 4) (w : Weight) :
    moments p w = (∑ i, w i, ∑ i, w i • p i) := by
  ext <;> simp [moments,LinearMap.sum_apply,Prod.fst_sum,Prod.snd_sum]

private lemma affine_kernel (p : Fin 7 → Point 4) :
    ∃ w t : Weight, moments p w = 0 ∧ moments p t = 0 ∧
      ∃ i j, w i*t j-t i*w j ≠ 0 := by
  have hr : Module.finrank ℝ (ℝ × Point 4) < Module.finrank ℝ Weight := by
    simp [Module.finrank_prod,Weight,Point]
  obtain ⟨w,hw,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := moments p) hr)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  change w i ≠ 0 at hi
  let A := (moments p).prod (LinearMap.proj i : Weight →ₗ[ℝ] ℝ)
  have hr' : Module.finrank ℝ ((ℝ × Point 4) × ℝ) < Module.finrank ℝ Weight := by
    simp [Module.finrank_prod,Weight,Point]
  obtain ⟨t,ht,hne'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A) hr')
  change (moments p t,t i) = 0 at ht
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne'
  change t j ≠ 0 at hj
  refine ⟨w,t,hw,congrArg Prod.fst ht,i,j,?_⟩
  simpa [show t i = 0 from congrArg Prod.snd ht] using mul_ne_zero hi hj

private lemma weighted_affine (p : Fin 7 → Point 4) {w : Weight} (hw : moments p w = 0)
    (L : Point 4 →ₗ[ℝ] ℝ) (b : ℝ) : ∑ i, w i * (L (p i)+b) = 0 := by
  rw [moments_apply] at hw
  have total : ∑ i, w i = 0 := congrArg Prod.fst hw
  have vector : ∑ i, w i • p i = 0 := congrArg Prod.snd hw
  have hL := congrArg L vector
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hL
  simp only [mul_add,sum_add_distrib,← sum_mul,total,hL,zero_mul,add_zero]

/-- **Remark 11, no convex 4-polytope.** No placement of the seven labelled vertices in
four-space gives each of the eleven tetrahedra a supporting affine hyperplane strict at all
other labels. This applies also to polytopes having additional vertices. -/
theorem remark11_not_strictly_supported (p : Fin 7 → Point 4) :
    ¬ ∀ F ∈ remark11Facets, ∃ L : Point 4 →ₗ[ℝ] ℝ, ∃ b : ℝ,
      (∀ i ∈ F, L (p i)+b=0) ∧ ∀ i ∉ F, 0 < L (p i)+b := by
  classical
  intro supports
  obtain ⟨w,t,hw,ht,i,j,hnonzero⟩ := affine_kernel p
  let D (i j : Fin 7) := w i*t j-t i*w j
  apply hnonzero
  apply minor_obstruction D (fun _ => by dsimp [D]; ring)
    (fun _ _ => by dsimp [D]; ring) (by dsimp [D]; ring) _ i j
  intro a b c hab hac hbc hf
  obtain ⟨L,z,onFace,offFace⟩ := supports _ hf
  let u (i : Fin 7) := L (p i)+z
  have es (v : Weight) (hv : moments p v = 0) :
      v a*u a + v b*u b + v c*u c = 0 := by
    have eq : ∑ i ∈ ({a,b,c} : Finset (Fin 7)), v i*u i = ∑ i, v i*u i := by
      refine sum_subset (subset_univ _) fun i _ hi => ?_
      exact mul_eq_zero_of_right _ (onFace i (Finset.mem_compl.mpr hi))
    rw [weighted_affine p hv L z] at eq
    simpa [hab,hac,hbc,add_assoc] using eq
  refine ⟨u a,offFace _ (by simp),u b,offFace _ (by simp),u c,offFace _ (by simp),?_⟩
  intro l
  dsimp only [D]
  linear_combination t l * es w hw - w l * es t ht

/-- In particular, the seven-vertex complex of Remark 11 has no inscribed
four-dimensional realization. The label set may be a proper subset of the
vertices of the prospective polytope. -/
theorem remark11_no_inscribed_realization :
    ¬ Nonempty (InscribedRealization sevenVertexComplex 4) := by
  classical
  rintro ⟨P⟩
  have singleton_mem (i : Fin 7) : {i} ∈ sevenVertexComplex.faces := by
    have covers : ∃ F ∈ remark11Facets, i ∈ F := by
      fin_cases i <;> first
        | exact ⟨{0,1,2,3},by decide,by decide⟩
        | exact ⟨{3,4,5,6},by decide,by decide⟩
    obtain ⟨F,hF,hi⟩ := covers
    exact ⟨singleton_nonempty _,F,hF,singleton_subset_iff.mpr hi⟩
  apply remark11_not_strictly_supported P.position
  intro F hF
  have nonempty : F.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    rintro rfl
    exact (by decide : (∅ : Finset (Fin 7)) ∉ remark11Facets) hF
  have face : F ∈ sevenVertexComplex.faces := ⟨nonempty,F,hF,Subset.refl F⟩
  obtain ⟨L,onFace,offFace,_⟩ := P.supports _ face
  refine ⟨-L,1,fun i hi => by simp [onFace i hi],?_⟩
  intro i hi
  have not_image : P.position i ∉ P.position '' (F : Set (Fin 7)) := by
    rintro ⟨j,hj,eq⟩
    exact hi (P.injective (singleton_mem j) (singleton_mem i) eq ▸ hj)
  have lt := offFace _ (P.labels (singleton_mem i)) not_image
  simp only [LinearMap.neg_apply]
  linarith

end FewVertices
