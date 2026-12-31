import RandomThresholds.Topology
import Mathlib.Algebra.Field.ZMod

/-! The actual mod-two branch parity and strict LM closed-core equality. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

variable {V E F : Type*} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq V]

open Classical in
/-- Since each genuine side occurs once, a face's mod-two incidence is
exactly its ordinary indicator. -/
theorem faceChain_modTwo (f : F) (e : E) :
    (X.faceChain (K := ZMod 2) f) e = if X.incident e f then 1 else 0 := by
  classical
  by_cases h : X.incident e f
  · simp only [h, ite_true]
    by_contra hne
    have he : (X.faceChain (K := ZMod 2) f) e = 0 := by
      have htwo : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by
        intro x hx
        fin_cases x <;> first | rfl | exact (hx rfl).elim
      exact htwo _ hne
    exact ((X.faceChain_apply_eq_zero_iff (K := ZMod 2) f e).mp he) h
  · simp only [h, ite_false]
    exact (X.faceChain_apply_eq_zero_iff (K := ZMod 2) f e).mpr h

/-- The boundary of the all-faces chain is the mod-two degree chain. -/
theorem boundary2_all_faces :
    X.boundary2 (K := ZMod 2) (fun _ => 1) = (fun e => (X.degree e : ZMod 2)) := by
  classical
  funext e
  change (∑ f : F, (1 : ZMod 2) • X.faceChain f) e = _
  rw [Finset.sum_apply]
  simp only [one_smul, X.faceChain_modTwo]
  rw [← Finset.sum_filter]
  simp [degree]

theorem odd_degree_cycle :
    X.boundary1 (K := ZMod 2) (fun e => (X.degree e : ZMod 2)) = 0 := by
  rw [← X.boundary2_all_faces]
  exact X.boundary1_boundary2 (K := ZMod 2) _

/-- A genuine non-loop edge has nonzero mod-two boundary. -/
theorem edgeBoundary_modTwo_ne_zero (e : E) :
    X.edgeBoundary (K := ZMod 2) e ≠ 0 := by
  intro h
  have he := congrFun h (X.endpoint e true)
  simp [edgeBoundary, (X.endpoint_ne e).symm] at he

/-- The degree-odd branch subgraph cannot consist of just one edge. -/
theorem not_unique_odd_degree (e : E) (he : (X.degree e : ZMod 2) = 1)
    (hrest : ∀ d : E, d ≠ e → (X.degree d : ZMod 2) = 0) : False := by
  have hsingle : (fun d : E => (X.degree d : ZMod 2)) = Pi.single e 1 := by
    funext d
    by_cases h : d = e
    · subst d
      simp [he]
    · simp [hrest d h, h]
  have hz := X.odd_degree_cycle
  rw [hsingle, X.boundary1_single] at hz
  exact X.edgeBoundary_modTwo_ne_zero e hz

/-- The LM face count form of the Euler identity. -/
theorem lm_closed_identity :
    (Fintype.card F : ℤ) = 2 * (Fintype.card V : ℤ) - 2 * X.chi +
      (3 * (Fintype.card F : ℤ) - 2 * Fintype.card E) := by
  simp [chi]
  ring

/-- Strict LM density, closedness and Euler characteristic ≤1 force
projective-plane numerical type, including exact degree two on every
actual edge. The otherwise possible single odd branch is ruled out by
the actual mod-two cycle, not a parity premise. -/
theorem lm_closed_equality
    (hdeg : ∀ e : E, 2 ≤ X.degree e)
    (hchi : X.chi ≤ 1)
    (hdense : (Fintype.card F : ℤ) < 2 * (Fintype.card V : ℤ)) :
    X.chi = 1 ∧ (Fintype.card F : ℤ) = 2 * ((Fintype.card V : ℤ) - 1) ∧
      ∀ e : E, X.degree e = 2 := by
  classical
  have hcl := X.closed_density hdeg
  have hcI : 2 * (Fintype.card E : ℤ) ≤ 3 * (Fintype.card F : ℤ) := by exact_mod_cast hcl
  have hi := X.lm_closed_identity
  have hchi' : X.chi = 1 := by omega
  have hb : 3 * Fintype.card F ≤ 2 * Fintype.card E + 1 := by omega
  have htotal := X.sum_degree
  have hbudget : (∑ d : E, (X.degree d - 2)) ≤ 1 := by
    have heqsum : (∑ d : E, ((X.degree d - 2) + 2)) = ∑ d : E, X.degree d := by
      apply Finset.sum_congr rfl
      intro d _
      exact Nat.sub_add_cancel (hdeg d)
    simp [Finset.sum_add_distrib] at heqsum
    rw [htotal] at heqsum
    omega
  have heq : ∀ e : E, X.degree e = 2 := by
    intro e
    by_contra hne
    have hde := hdeg e
    have hsingle : X.degree e - 2 ≤ ∑ d : E, (X.degree d - 2) :=
      Finset.single_le_sum (f := fun d : E => X.degree d - 2) (fun i _ => Nat.zero_le _) (Finset.mem_univ e)
    have h3 : X.degree e = 3 := by omega
    have herase : ∑ d ∈ Finset.univ.erase e, (X.degree d - 2) = 0 := by
      have hsplit := Finset.sum_erase_add Finset.univ (fun d : E => X.degree d - 2) (Finset.mem_univ e)
      omega
    have hd2 (d : E) (hd : d ≠ e) : X.degree d = 2 := by
      have hds : X.degree d - 2 ≤ ∑ k ∈ Finset.univ.erase e, (X.degree k - 2) :=
        Finset.single_le_sum (f := fun d : E => X.degree d - 2) (fun i _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hd,Finset.mem_univ d⟩)
      have hdg := hdeg d
      omega
    apply X.not_unique_odd_degree e
    · rw [h3]
      decide
    · intro d hd
      rw [hd2 d hd]
      decide
  have hsum : 3 * Fintype.card F = 2 * Fintype.card E := by
    rw [← htotal]
    simp [heq,Nat.mul_comm]
  exact ⟨hchi', by omega, heq⟩


/-- At each vertex the parity of incident degree-odd edges is even. -/
theorem vertex_branch_parity (v : V) :
    (∑ e : E, if X.endpoint e false = v ∨ X.endpoint e true = v then
      (X.degree e : ZMod 2) else 0) = 0 := by
  classical
  have hz := congrFun X.odd_degree_cycle v
  change (∑ e : E, (X.degree e : ZMod 2) • X.edgeBoundary e) v = 0 at hz
  rw [Finset.sum_apply] at hz
  have hsum : (∑ e : E, ((X.degree e : ZMod 2) • X.edgeBoundary e) v) =
      ∑ e : E, if X.endpoint e false = v ∨ X.endpoint e true = v then
        (X.degree e : ZMod 2) else 0 := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases hf : X.endpoint e false = v
    · have ht : X.endpoint e true ≠ v := fun h => X.endpoint_ne e (hf.trans h.symm)
      have hs : (X.edgeBoundary (K := ZMod 2) e) v = 1 := by
        simp [edgeBoundary, hf,Ne.symm ht]
      change (X.degree e : ZMod 2) * X.edgeBoundary e v = _
      simp [hs,hf]
    · by_cases ht : X.endpoint e true = v
      · have hs : (X.edgeBoundary (K := ZMod 2) e) v = 1 := by
          simp [edgeBoundary, ht,Ne.symm hf]
        change (X.degree e : ZMod 2) * X.edgeBoundary e v = _
        simp [hs,ht]
      · have hs : (X.edgeBoundary (K := ZMod 2) e) v = 0 := by
          simp [edgeBoundary, Ne.symm hf,Ne.symm ht]
        change (X.degree e : ZMod 2) * X.edgeBoundary e v = _
        simp [hs,hf,ht]
  exact hsum.symm.trans hz

/-- A small strict LM closed rational-cycle support has branch excess at
most three; the Euler-one case is exactly degree two. -/
theorem lm_closed_small_excess
    (hdeg : ∀ e : E, 2 ≤ X.degree e)
    (hchi : X.chi ≤ 2)
    (hdense : (Fintype.card F : ℤ) < 2 * (Fintype.card V : ℤ)) :
    (X.chi = 1 ∧ ∀ e : E, X.degree e = 2) ∨
      (X.chi = 2 ∧ (∑ e : E, (X.degree e - 2)) ≤ 3) := by
  classical
  have hcl := X.closed_density hdeg
  have hci : (2 * Fintype.card E : ℤ) ≤ 3 * Fintype.card F := by exact_mod_cast hcl
  have hi := X.lm_closed_identity
  have hcase : X.chi = 1 ∨ X.chi = 2 := by omega
  rcases hcase with h | h
  · exact Or.inl ⟨h,(X.lm_closed_equality hdeg (by omega) hdense).2.2⟩
  · refine Or.inr ⟨h,?_⟩
    have heqsum : (∑ d : E, ((X.degree d - 2) + 2)) = ∑ d : E, X.degree d := by
      apply Finset.sum_congr rfl
      intro d _
      exact Nat.sub_add_cancel (hdeg d)
    simp [Finset.sum_add_distrib] at heqsum
    rw [X.sum_degree] at heqsum
    omega

end TriComplex
end RandomThresholds
