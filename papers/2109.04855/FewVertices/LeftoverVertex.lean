module

public import FewVertices.Defs
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! # An affine realization when the two missing faces leave a vertex free -/

noncomputable section

namespace FewVertices

open TopComb Finset

/-- If two disjoint nonempty missing faces leave a vertex free, the free vertex
serves as the origin. For each missing face, the assigned position of its first
vertex is minus the sum of the positions of its other vertices. -/
theorem embedsLinearly_of_leftover {d : ℕ} (K : Cx (d+2))
    {S T : Finset (Fin (d+3))} (hd : Disjoint S T) (hS : S.Nonempty) (hT : T.Nonempty)
    (sMissing : S ∉ K.faces) (tMissing : T ∉ K.faces) {r : Fin (d+3)}
    (hrS : r ∉ S) (hrT : r ∉ T) : EmbedsLinearly K d := by
  classical
  obtain ⟨a,ha⟩ := hS
  obtain ⟨b,hb⟩ := hT
  have hab : a ≠ b := fun h => disjoint_left.mp hd ha (h ▸ hb)
  have har : a ≠ r := fun h => hrS (h ▸ ha)
  have hbr : b ≠ r := fun h => hrT (h ▸ hb)
  let remaining : Finset (Fin (d+3)) := {a,b,r}ᶜ
  have hcard : remaining.card = d := by
    change ({a,b,r}ᶜ : Finset (Fin (d+3))).card = d
    rw [card_compl]
    simp [hab, har, hbr]
  let idx := (finCongr hcard.symm).trans remaining.equivFin.symm
  let p (v : Fin (d+3)) : Point d := (EuclideanSpace.equiv (Fin d) ℝ).symm fun i =>
    let j := (idx i).val
    (if v = j then 1 else 0) - (if j ∈ S ∧ v = a then 1 else 0)
      - (if j ∈ T ∧ v = b then 1 else 0)
  refine ⟨p, ?_⟩
  intro x hx y hy heq
  have eval (z : Fin (d+3) → ℝ) (i : Fin d) :
      (∑ v, z v • p v) i = z (idx i).val -
        (if (idx i).val ∈ S then z a else 0) - (if (idx i).val ∈ T then z b else 0) := by
    change (WithLp.ofLp (∑ v, z v • p v)) i = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [p, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h1 : (idx i).val ∈ S <;> by_cases h2 : (idx i).val ∈ T <;>
      simp [h1,h2,mul_sub,sum_sub_distrib,mul_ite]
  have coordinates (j : Fin (d+3)) (hja : j ≠ a) (hjb : j ≠ b) (hjr : j ≠ r) :
      x j - y j = (if j ∈ S then x a - y a else 0) + (if j ∈ T then x b - y b else 0) := by
    have hj : j ∈ remaining := by simp [remaining,hja,hjb,hjr]
    let i := idx.symm ⟨j,hj⟩
    have he : (idx i).val = j := congrArg Subtype.val (idx.apply_symm_apply ⟨j,hj⟩)
    have h := congrArg (fun z : Point d => z i) heq
    simp only [eval,he] at h
    by_cases h1 : j ∈ S <;> by_cases h2 : j ∈ T <;> simp [h1,h2] at h ⊢ <;> linarith
  have sEqual (j : Fin (d+3)) (hj : j ∈ S) : x j - y j = x a - y a := by
    rcases eq_or_ne j a with rfl | hj'
    · rfl
    · have hjT : j ∉ T := fun h => disjoint_left.mp hd hj h
      have hjb : j ≠ b := fun h => hjT (h ▸ hb)
      have hjr : j ≠ r := fun h => hrS (h ▸ hj)
      simpa [hj,hjT] using coordinates j hj' hjb hjr
  have tEqual (j : Fin (d+3)) (hj : j ∈ T) : x j - y j = x b - y b := by
    rcases eq_or_ne j b with rfl | hj'
    · rfl
    · have hjS : j ∉ S := fun h => disjoint_left.mp hd h hj
      have hja : j ≠ a := fun h => hjS (h ▸ ha)
      have hjr : j ≠ r := fun h => hrT (h ▸ hj)
      simpa [hj,hjS] using coordinates j hja hj' hjr
  have zeroDifference (B : Finset (Fin (d+3))) (hne : B.Nonempty)
      (hmiss : B ∉ K.faces) (c : ℝ) (hB : ∀ j ∈ B, x j - y j = c) : c = 0 := by
    rcases lt_trichotomy c 0 with hneg | hzero | hpos
    · exfalso
      apply hmiss (K.down_closed _ hy.2.2 _ (fun j hj => mem_supp.mpr ?_) hne)
      linarith [hx.1 j, hB j hj]
    · exact hzero
    · exfalso
      apply hmiss (K.down_closed _ hx.2.2 _ (fun j hj => mem_supp.mpr ?_) hne)
      linarith [hy.1 j, hB j hj]
  have az := zeroDifference S ⟨a,ha⟩ sMissing _ sEqual
  have bz := zeroDifference T ⟨b,hb⟩ tMissing _ tEqual
  have away (j : Fin (d+3)) (hjr : j ≠ r) : x j = y j := by
    rcases eq_or_ne j a with rfl | hja
    · exact sub_eq_zero.mp az
    rcases eq_or_ne j b with rfl | hjb
    · exact sub_eq_zero.mp bz
    exact sub_eq_zero.mp (by simp [coordinates j hja hjb hjr,az,bz])
  ext j
  rcases eq_or_ne j r with hjr | hjr
  · subst j
    have he : ∑ i ∈ univ.erase r, x i = ∑ i ∈ univ.erase r, y i :=
      sum_congr rfl (fun i hi => away i (mem_erase.mp hi).1)
    linarith [sum_erase_add (s := univ) x (mem_univ r), sum_erase_add (s := univ) y (mem_univ r),
      hx.2.1, hy.2.1]
  · exact away j hjr

end FewVertices
