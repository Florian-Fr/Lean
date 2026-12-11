module

public import TopComb.Cohomology.Flags.OrthogonalCuts
public import TopComb.Cohomology.Projective.ProductClasses
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Cohomology.Singular

public section

/-!
# The staircase of orthogonality cuts

Impose orthogonality row by row on a Cartesian product of projective
spaces. At each cut the untouched coordinate already has its top power.
The surviving monomial has exponents `N-m,…,N-1` on `m` orthogonal lines.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/FlagStaircase.lean`.
-/

noncomputable section
namespace TopComb.Geometry.LineConfigurations

open CategoryTheory ContinuousMap IntegralCup Postnikov
open scoped InnerProductSpace
attribute [local instance 1500] ModuleCat.instLinear

private def edge (m k t : ℕ) (u v : Fin m) : Prop :=
  u.val < v.val ∧ (u.val < k ∨ (u.val = k ∧ v.val < t))

private def weight (D m k t : ℕ) (u : Fin m) : ℕ :=
  if u.val < k then D-(m-1-u.val) else if u.val=k then D-(t-(k+1)) else D

private def stage {D m : ℕ} (x : IH (ComplexLines (D+1)) 2) (k t : ℕ) : Prop :=
  ∀ {M : Coeff} (g : integers ⟶ M), Function.Injective g → ∀ c : ℤ, c ≠ 0 →
    changeCoeff g _ (c • monomial (cls (edge m k t) x) (weight D m k t)) ≠ 0

private theorem start {D m : ℕ} (x : IH (ComplexLines (D+1)) 2) (hx : pairsNonzero (powerClass x D)) :
    stage (m := m) x 0 1 := by
  let f : C(Fin m → ComplexLines (D+1), Config (D+1) m (edge m 0 1)) :=
    ⟨fun v => ⟨v, fun i j h => False.elim (by unfold edge at h; omega)⟩, continuous_id.subtype_mk _⟩
  have w : weight D m 0 1 = fun _ => D := by funext i; simp [weight]
  have eq (i : Fin m) : pull f integers 2 (cls (edge m 0 1) x i) = pull (coord i) integers 2 x := by
    change pull f integers 2 (pull _ integers 2 x) = _
    rw [←pull_comp]; rfl
  intro M g hg z hz he
  have h := congrArg (pull f M _) he
  rw [change_pull, map_zsmul, monomial_map, funext eq, w, map_zero] at h
  apply change_nonzero_of_pair _ _ g hg h
  obtain ⟨c,hc⟩ := cartesian_top x D hx m
  refine ⟨c,?_⟩
  rw [map_zsmul]
  exact mul_ne_zero hz hc

private theorem step {D m k t : ℕ} (hm : m ≤ D+1) (hkt : k<t) (ht : t<m)
    (x : IH (ComplexLines (D+1)) 2) (nil : powerClass x (D+1)=0)
    (h : stage (m := m) x k t) : stage (m := m) x k (t+1) := by
  let i : Fin m := ⟨k,by omega⟩
  let j : Fin m := ⟨t,ht⟩
  have : Nonempty (ComplexLines (D+1)) := ((TauCeti.finiteGrassmannian.nonempty_iff_le (𝕜 := ℂ)).mpr (by omega : 1 ≤ D+1)).map (euclideanLinesHomeomorph _).symm
  intro M g hg c hc
  apply cut_monomial (R := edge m k t) i j g c x (weight D m k t) (weight D m k (t+1)) _ _ _ _ _ _ _ (h g hg c hc)
  · intro he; have : k=t := congrArg Fin.val he; omega
  · intro v hv; change t<v.val ∧ (t<k ∨ t=k ∧ v.val<t) at hv; omega
  · intro u hu; change u.val<t ∧ (u.val<k ∨ u.val=k ∧ t<t) at hu
    change u.val<k ∧ (u.val<k ∨ u.val=k ∧ k<t)
    omega
  · intro u v he
    change u.val<v.val ∧ (u.val<k ∨ u.val=k ∧ v.val<t+1) at he
    by_cases hv : v.val=t ∧ u.val=k
    · exact Or.inr ⟨Fin.ext hv.2, Fin.ext hv.1⟩
    · left; unfold edge; omega
  · simp only [weight, i, lt_self_iff_false, ↓reduceIte]
    omega
  · intro u hu
    have hk : u.val ≠ k := fun he => hu (Fin.ext he)
    simp [weight,hk]
  · have w : weight D m k (t+1) j = D := by simp [weight,j,show ¬t<k by omega,show t≠k by omega]
    rw [w, ←act_powerClass]
    change act (powerClass (pull _ integers 2 x) (D+1)) = 0
    rw [←powerClass_map, nil, map_zero, act_zero]

private theorem rows {D m : ℕ} (hm : m ≤ D+1) (x : IH (ComplexLines (D+1)) 2)
    (hn : powerClass x (D+1)=0) (hx : pairsNonzero (powerClass x D)) :
    ∀ k, k ≤ m → stage (m := m) x k (k+1) := by
  intro k
  induction k with
  | zero => exact fun _ => start x hx
  | succ k ih =>
    intro hk
    have row : ∀ t, k+1 ≤ t → t ≤ m → stage (m := m) x k t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => ih (by omega)
      | succ t hkt ind => exact fun htm => step hm (by omega) (by omega) x hn (ind (by omega))
    have he : edge m k m = edge m (k+1) (k+2) := by
      funext u v; apply propext; unfold edge; have := v.isLt; omega
    have hw : weight D m k m = weight D m (k+1) (k+2) := by
      funext u; unfold weight; split_ifs <;> omega
    have hs : stage (m := m) x k m := row m hk le_rfl
    unfold stage at hs ⊢
    rw [he,hw] at hs
    intro M g hg c hc
    exact hs g hg c hc

/-- The staircase monomial on the space of ordered mutually orthogonal complex
lines. It has full degree in every partial flag of `m` successive lines. -/
theorem staircase_detected (D m : ℕ) (hm : m ≤ D+1) :
    ∃ x : IH (ComplexLines (D+1)) 2, ∀ {M : Coeff} (g : integers ⟶ M), Function.Injective g →
      ∀ c : ℤ, c ≠ 0 → changeCoeff g _
        (c • monomial (cls (fun i j : Fin m => i<j) x) (fun i => D-(m-1-i.val))) ≠ 0 := by
  obtain ⟨x,hn,hx⟩ := projective_top D
  have he : edge m m (m+1) = fun i j : Fin m => i<j := by
    funext u v; apply propext; simp [edge,u.isLt]
  have hw : weight D m m (m+1) = fun i : Fin m => D-(m-1-i.val) := by
    funext u; simp [weight,u.isLt]
  have hs : stage (m := m) x m (m+1) := rows hm x hn hx m le_rfl
  unfold stage at hs
  rw [he,hw] at hs
  exact ⟨x,hs⟩

/-- The staircase has infinite additive order with integral coefficients. -/
theorem staircase_infinite_order (D m : ℕ) (hm : m ≤ D+1) :
    ∃ x : IH (ComplexLines (D+1)) 2, ∀ c : ℤ, c ≠ 0 →
      c • monomial (cls (fun i j : Fin m => i<j) x) (fun i => D-(m-1-i.val)) ≠ 0 := by
  obtain ⟨x,hx⟩ := staircase_detected D m hm
  exact ⟨x,fun c hc => by simpa only [change_id] using hx (𝟙 integers) Function.injective_id c hc⟩

theorem staircase_nonzero (D m : ℕ) (hm : m ≤ D+1) :
    ∃ x : IH (ComplexLines (D+1)) 2,
      monomial (cls (fun i j : Fin m => i<j) x) (fun i => D-(m-1-i.val)) ≠ 0 := by
  obtain ⟨x,hx⟩ := staircase_infinite_order D m hm
  exact ⟨x, by simpa only [one_zsmul] using hx 1 one_ne_zero⟩

end TopComb.Geometry.LineConfigurations
