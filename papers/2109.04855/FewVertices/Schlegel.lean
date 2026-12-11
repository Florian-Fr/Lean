module

public import FewVertices.Defs
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# The Schlegel diagram for two complementary missing blocks

Place the vertices of the omitted facet at an affine basis. The two remaining
vertices have barycentric coordinates proportional to 1, 2 on its two parts,
and 2, 1, respectively. The signs of an affine dependence in this configuration
force one of the three missing faces to lie in one of its two strict sign sets.
-/

noncomputable section
namespace FewVertices

open TopComb Finset

variable {N d : ℕ}

/-- Realize prescribed barycentric coordinates in a simplex with `d+1` vertices. -/
private theorem embeds_of_coordinates (K : Cx N) {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = d+1) (c : Fin (N+1) → ι → ℝ)
    (hmass : ∀ i, ∑ j, c i j = 1)
    (hsep : ∀ {x y}, x ∈ K.space → y ∈ K.space →
      (∀ j, ∑ i, (x i-y i)*c i j = 0) → x = y) : EmbedsLinearly K d := by
  obtain ⟨B⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (k := ℝ) (V := Point d) (P := Point d) (by simpa using hcard)
  let p (i : Fin (N+1)) := ∑ j, c i j • B j
  refine ⟨p, fun x hx y hy he => hsep hx hy ?_⟩
  let z (i : Fin (N+1)) := x i-y i
  let t (j : ι) := ∑ i, z i * c i j
  have htotal : ∑ i, z i = 0 := by simp [z, sum_sub_distrib, hx.2.1, hy.2.1]
  have ht : ∑ j, t j = 0 := by
    dsimp only [t]
    rw [sum_comm]
    simpa only [← mul_sum, hmass, mul_one] using htotal
  have hv : ∑ j, t j • B j = 0 := by
    calc
      _ = ∑ j, ∑ i, z i • (c i j • B j) := by simp [t, sum_smul, mul_smul]
      _ = ∑ i, z i • p i := by rw [sum_comm]; simp [p, smul_sum]
      _ = 0 := by simpa [z, sub_smul, sum_sub_distrib] using sub_eq_zero.mpr he
  exact fun j => affineIndependent_iff.mp B.ind univ t ht hv j (mem_univ _)

/-- Differences between two points in the complex cannot have one strict sign
over an entire missing face. -/
private theorem missing_face_signs (K : Cx N) {B : Finset (Fin (N+1))}
    (hB : B ∉ K.faces) (hne : B.Nonempty) {x y} (hx : x ∈ K.space) (hy : y ∈ K.space)
    {r s : ℝ} (hvals : ∀ i ∈ B, x i-y i=r ∨ x i-y i=s) :
    (r ≤ 0 ∨ s ≤ 0) ∧ (0 ≤ r ∨ 0 ≤ s) := by
  constructor
  · by_contra! h
    apply hB (K.down_closed _ hx.2.2 B (fun i hi => mem_supp.mpr ?_) hne)
    have hpos : 0 < x i-y i := (hvals i hi).elim (fun he => he ▸ h.1) (fun he => he ▸ h.2)
    exact ((hy.1 i).trans_lt (sub_pos.mp hpos)).ne'
  · by_contra! h
    apply hB (K.down_closed _ hy.2.2 B (fun i hi => mem_supp.mpr ?_) hne)
    have hneg : x i-y i < 0 := (hvals i hi).elim (fun he => he ▸ h.1) (fun he => he ▸ h.2)
    exact ((hx.1 i).trans_lt (sub_neg.mp hneg)).ne'

private theorem sign_cancel {u v : ℝ}
    (hs : (u ≤ 0 ∨ 0 ≤ u+2*v) ∧ (0 ≤ u ∨ u+2*v ≤ 0))
    (ht : (v ≤ 0 ∨ 0 ≤ 2*u+v) ∧ (0 ≤ v ∨ 2*u+v ≤ 0))
    (hf : (0 ≤ u+2*v ∨ 0 ≤ 2*u+v) ∧ (u+2*v ≤ 0 ∨ 2*u+v ≤ 0)) : u=0 ∧ v=0 := by
  grind

/-- A complex missing the two complementary blocks and the facet obtained by
deleting one chosen vertex of each has an explicit linear embedding in dimension `d`. -/
theorem embedsLinearly_of_missing_facet (K : Cx (d+2)) {S T : Finset (Fin (d+3))}
    (hd : Disjoint S T) (hcover : S ∪ T = univ) {a b : Fin (d+3)} (ha : a ∈ S) (hb : b ∈ T)
    (hS : S ∉ K.faces) (hT : T ∉ K.faces) (hF : ({a,b} : Finset (Fin (d+3)))ᶜ ∉ K.faces) :
    EmbedsLinearly K d := by
  classical
  have hab : a ≠ b := fun h => disjoint_left.mp hd (h ▸ ha) hb
  let F := ({a,b} : Finset (Fin (d+3)))ᶜ
  have hmem (i : Fin (d+3)) : i ∈ F ↔ i ≠ a ∧ i ≠ b := by simp [F]
  have hcard : #F = d+1 := by simp [F, card_compl, hab]
  have hne : F.Nonempty := card_pos.mp (by omega)
  let A (j : F) : ℝ := if j.val ∈ S then 1 else 2
  let B (j : F) : ℝ := if j.val ∈ S then 2 else 1
  let M := ∑ j, A j
  let P := ∑ j, B j
  have : Nonempty F := hne.to_subtype
  have hM : 0 < M := sum_pos (fun j _ => by dsimp [A]; split <;> norm_num) univ_nonempty
  have hP : 0 < P := sum_pos (fun j _ => by dsimp [B]; split <;> norm_num) univ_nonempty
  let c (i : Fin (d+3)) (j : F) : ℝ :=
    (if i=j.val then 1 else 0) + (if i=a then A j/M else 0) + (if i=b then B j/P else 0)
  have first (i : Fin (d+3)) : ∑ j : F, (if i=j.val then (1:ℝ) else 0) =
      if i∈F then 1 else 0 := by
    by_cases hi : i ∈ F
    · let t : F := ⟨i,hi⟩
      have hiff (j : F) : i=j.val ↔ j=t := ⟨fun h => Subtype.ext h.symm, fun h => h ▸ rfl⟩
      simp [hiff,hi]
    · have hw (j : F) : i ≠ j.val := fun h => hi (h ▸ j.property)
      simp [hw,hi]
  have normA : ∑ j, A j/M = 1 := by rw [← sum_div]; exact div_self hM.ne'
  have normB : ∑ j, B j/P = 1 := by rw [← sum_div]; exact div_self hP.ne'
  have mass (i : Fin (d+3)) : ∑ j, c i j = 1 := by
    have msA : (∑ j, if i=a then A j/M else 0) = if i=a then 1 else 0 := by
      by_cases hi : i=a <;> simp only [hi, ite_true, ite_false, normA, sum_const_zero]
    have msB : (∑ j, if i=b then B j/P else 0) = if i=b then 1 else 0 := by
      by_cases hi : i=b <;> simp only [hi, ite_true, ite_false, normB, sum_const_zero]
    simp only [c, sum_add_distrib, first, msA, msB]
    by_cases ia : i=a
    · subst i; simp [hmem, hab]
    · by_cases ib : i=b
      · subst i; simp [hmem, hab.symm]
      · simp [hmem,ia,ib]
  apply embeds_of_coordinates K (by simpa using hcard) c mass
  intro x y hx hy hc
  let z (i : Fin (d+3)) := x i-y i
  let u := z a / M
  let v := z b / P
  have za : z a = u*M := (div_mul_cancel₀ _ hM.ne').symm
  have zb : z b = v*P := (div_mul_cancel₀ _ hP.ne').symm
  have hc' (j : F) : z j.val + u*A j + v*B j = 0 := by
    have H := hc j
    change ∑ i, z i * c i j = 0 at H
    simp only [c, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, ite_true] at H
    simpa only [u, v, div_mul_eq_mul_div, mul_div_assoc] using H
  have zS (j : F) (hj : j.val ∈ S) : z j.val = -(u+2*v) := by
    have H := hc' j
    simp [A,B,hj] at H
    linarith
  have zT (j : F) (hj : j.val ∉ S) : z j.val = -(2*u+v) := by
    have H := hc' j
    simp [A,B,hj] at H
    linarith
  have svals (i : Fin (d+3)) (hi : i∈S) : z i=u*M ∨ z i= -(u+2*v) := by
    by_cases ia : i=a
    · exact Or.inl (ia ▸ za)
    · have ib : i ≠ b := fun h => disjoint_left.mp hd (h ▸ hi) hb
      exact Or.inr (zS ⟨i,(hmem i).mpr ⟨ia,ib⟩⟩ hi)
  have tvals (i : Fin (d+3)) (hi : i∈T) : z i=v*P ∨ z i= -(2*u+v) := by
    by_cases ib : i=b
    · exact Or.inl (ib ▸ zb)
    · have ia : i ≠ a := fun h => disjoint_left.mp hd ha (h ▸ hi)
      exact Or.inr (zT ⟨i,(hmem i).mpr ⟨ia,ib⟩⟩ fun h => disjoint_left.mp hd h hi)
  have fvals (i : Fin (d+3)) (hi : i∈F) : z i= -(u+2*v) ∨ z i= -(2*u+v) := by
    by_cases hs : i∈S
    · exact Or.inl (zS ⟨i,hi⟩ hs)
    · exact Or.inr (zT ⟨i,hi⟩ hs)
  have hs := missing_face_signs K hS ⟨a,ha⟩ hx hy svals
  have ht := missing_face_signs K hT ⟨b,hb⟩ hx hy tvals
  have hf := missing_face_signs K hF hne hx hy fvals
  have nonposM : u*M ≤ 0 ↔ u ≤ 0 := by simpa only [zero_mul] using (mul_le_mul_iff_of_pos_right hM : u*M ≤ 0*M ↔ u ≤ 0)
  have nonposP : v*P ≤ 0 ↔ v ≤ 0 := by simpa only [zero_mul] using (mul_le_mul_iff_of_pos_right hP : v*P ≤ 0*P ↔ v ≤ 0)
  simp only [nonposM, mul_nonneg_iff_of_pos_right hM, neg_nonpos, neg_nonneg] at hs
  simp only [nonposP, mul_nonneg_iff_of_pos_right hP, neg_nonpos, neg_nonneg] at ht
  simp only [neg_nonpos, neg_nonneg] at hf
  have hz : u=0 ∧ v=0 := sign_cancel hs ht hf
  funext i
  apply sub_eq_zero.mp
  change z i=0
  have hi : i∈S ∨ i∈T := mem_union.mp (hcover ▸ mem_univ i)
  rcases hi with hi | hi
  · rcases svals i hi with h | h <;> simpa [hz.1,hz.2] using h
  · rcases tvals i hi with h | h <;> simpa [hz.1,hz.2] using h

/-- Every proper subcomplex of the join of two complementary simplex boundaries
omits a maximal facet and hence admits the Schlegel embedding. -/
theorem embedsLinearly_of_proper_twoBlocks (K : Cx (d+2)) {S T : Finset (Fin (d+3))}
    (hd : Disjoint S T) (hcover : S ∪ T = univ)
    (hsub : K.faces ⊆ (sigmaF {S,T}).faces) (hne : K ≠ sigmaF {S,T}) : EmbedsLinearly K d := by
  classical
  have extCx {X Y : Cx (d+2)} (h : X.faces=Y.faces) : X=Y := by
    cases X
    cases Y
    congr
  have hproper : ¬ (sigmaF {S,T}).faces ⊆ K.faces :=
    fun h => hne (extCx (Set.Subset.antisymm hsub h))
  obtain ⟨f, hf, hfK⟩ := Set.not_subset.mp hproper
  have hf' : f.Nonempty ∧ ∀ U ∈ ({S,T} : Set (Finset (Fin (d+3)))), ¬ U ⊆ f := hf
  obtain ⟨a, ha, haf⟩ := Finset.not_subset.mp (hf'.2 S (by simp))
  obtain ⟨b, hb, hbf⟩ := Finset.not_subset.mp (hf'.2 T (by simp))
  apply embedsLinearly_of_missing_facet K hd hcover ha hb
  · intro h
    exact (hsub h).2 S (by simp) (Subset.refl _)
  · intro h
    exact (hsub h).2 T (by simp) (Subset.refl _)
  · intro h
    apply hfK (K.down_closed _ h f (fun i hi => ?_) hf'.1)
    have hia : i ≠ a := fun he => haf (he ▸ hi)
    have hib : i ≠ b := fun he => hbf (he ▸ hi)
    simp [hia, hib]

end FewVertices
