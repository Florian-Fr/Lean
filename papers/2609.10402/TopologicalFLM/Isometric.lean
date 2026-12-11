module

public import TopologicalFLM.Facets
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Ball
open Module Metric Signed
variable {X J T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (u : J → X)

def LOne [Fintype T] (w : T → X) := ∀ a : T → ℝ, ‖∑ i, a i • w i‖ = ∑ i, |a i|
def PairOne (x y : X) := ∀ a b : ℝ, ‖a • x + b • y‖ = |a|+|b|

theorem LOne.unit [Fintype T] {w : T → X} (h : LOne w) (i : T) : ‖w i‖ = 1 := by
  classical
  simpa [abs_ite] using h (fun j => if j = i then 1 else 0)

theorem normer (h : PolyBall u) (x : X) : ∃ f : Dual ℝ X, Good u f ∧ f x = ‖x‖ := by
  obtain ⟨f,hf,hx⟩ := exists_dual_vector'' ℝ x
  refine ⟨f.toLinearMap,fun i => ?_,hx⟩
  have hi : ‖u i‖ ≤ 1 := h.unit u (.inl i)
  calc
    _ = ‖f (u i)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f‖ * ‖u i‖ := f.le_opNorm _
    _ ≤ 1 := by nlinarith [norm_nonneg (u i)]

/-- Some signed generator belongs to every supporting hyperplane through x.
The assertion is stable under convex combinations. -/
theorem common_label (h : PolyBall u) (x : X) (hx : ‖x‖ ≤ 1) :
    ∃ j, ∀ f, Good u f → f x = 1 → f (signed u j) = 1 := by
  let P := {x : X | ‖x‖ ≤ 1 ∧ ∃ j, ∀ f, Good u f → f x = 1 → f (signed u j) = 1}
  have sub : range (signed u) ⊆ P := by
    rintro _ ⟨j,rfl⟩
    exact ⟨h.unit u j,j,fun _ _ hf => hf⟩
  have conv : Convex ℝ P := by
    rintro y ⟨hy,i,hi⟩ z ⟨hz,j,hj⟩ a b ha hb hab
    have hl : ‖a • y + b • z‖ ≤ 1 := by
      have hh := norm_add_le (a • y) (b • z)
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb] at hh
      nlinarith
    by_cases hp : a = 0
    · subst a; simp only [zero_add] at hab; subst b
      exact ⟨hl,j,by simpa using hj⟩
    refine ⟨hl,i,fun f hf he => hi f hf ?_⟩
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
    have hf1 := (h.eval_le u hf y).trans hy
    have hf2 := (h.eval_le u hf z).trans hz
    by_contra hn
    nlinarith [mul_pos (lt_of_le_of_ne ha (Ne.symm hp)) (sub_pos.mpr (hf1.lt_of_ne hn))]
  exact (convexHull_min sub conv (show x ∈ convexHull ℝ (range (signed u)) by rw [h]; simpa)).2

theorem good_neg {f : Dual ℝ X} (hf : Good u f) : Good u (-f) := by intro j; simpa using hf j

theorem LOne.signs [Fintype T] (h : PolyBall u) {w : T → X} (hw : LOne w)
    (s : T → Bool) : ∃ f, Good u f ∧ ∀ i, f (w i) = if s i then (1 : ℝ) else -1 := by
  let a := fun i => if s i then (1 : ℝ) else -1
  obtain ⟨f,hf,he⟩ := normer u h (∑ i, a i • w i)
  rw [hw a,map_sum] at he
  have le (i) : f (a i • w i) ≤ |a i| := by
    simpa [norm_smul,hw.unit] using h.eval_le u hf (a i • w i)
  have eq := (Finset.sum_eq_sum_iff_of_le (fun i _ => le i)).mp he
  refine ⟨f,hf,fun i => ?_⟩
  specialize eq i (Finset.mem_univ _)
  cases e : s i <;> simp [a,e] at eq ⊢ <;> linarith

variable [Fintype J]

theorem shattered_one (h : PolyBall u) (C : Finset J) (hs : Sign.Shattered (incidence u) C) :
    LOne (fun i : ↥C => u i.val) := by
  classical
  intro a
  let s := fun j => if hj : j ∈ C then decide (0 ≤ a ⟨j,hj⟩) else false
  obtain ⟨f,hf⟩ := hs s
  have he (i : ↥C) : f.val (a i • u i) = |a i| := by
    have hh : f.val (u i) = if 0 ≤ a i then 1 else -1 := by simpa [s,incidence] using hf i i.property
    rw [map_smul,smul_eq_mul,hh]
    by_cases hn : 0 ≤ a i
    · simp [hn,abs_of_nonneg hn]
    · simp [hn,abs_of_neg (lt_of_not_ge hn)]
  apply le_antisymm
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hi : ‖u i.val‖ ≤ 1 := h.unit u (.inl i.val)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hi
  · have hh := h.eval_le u f.property.1 (∑ i, a i • u i.val)
    simpa only [map_sum,he] using hh

/-- Every isometric family can be replaced by a shattered family of signed generators. -/
theorem one_le_vc [Fintype T] (h : PolyBall u) {w : T → X} (hw : LOne w) :
    Fintype.card T ≤ Sign.vc (incidence u) := by
  classical
  choose j hj using fun i => common_label u h (w i) (hw.unit i).le
  have row (s : T → Bool) : ∃ f : Facet u, ∀ i, f.val (signed u (j i)) = if s i then 1 else -1 := by
    obtain ⟨f,hf,he⟩ := hw.signs u h s
    obtain ⟨g,hg⟩ := extend u hf
    have tr (x) (hx : f (signed u x) = 1) : g.val (signed u x) = 1 :=
      (mem_active _ _ _).mp (hg ((mem_active _ _ _).mpr hx))
    refine ⟨g,fun i => ?_⟩
    specialize he i
    cases e : s i <;> simp [e] at he ⊢
    · have hn := hj i (-f) (good_neg u hf) (by simp [he])
      have hh := tr (flip J (j i)) (by rw [signed_flip,map_neg]; exact hn)
      rw [signed_flip,map_neg] at hh
      linarith
    · exact tr _ (hj i f hf he)
  have assign (s : T → Bool) : ∃ f : Facet u, ∀ i, f.val (u (base (j i))) = if s i then 1 else -1 := by
    obtain ⟨f,hf⟩ := row (fun i => Sum.elim (fun _ => s i) (fun _ => !(s i)) (j i))
    refine ⟨f,fun i => ?_⟩
    specialize hf i
    cases e : j i <;> cases t : s i <;> simp [e,t,signed] at hf ⊢ <;> linarith
  let b := fun i => base (j i)
  have inj : Function.Injective b := by
    intro i l he
    by_contra hn
    obtain ⟨f,hf⟩ := assign (fun x => decide (i = x))
    have h1 := hf i
    have h2 := hf l
    unfold b at he
    rw [he] at h1
    simp [hn] at h1 h2
    linarith
  let C := Finset.univ.image b
  have hC : Sign.Shattered (incidence u) C := by
    intro s
    obtain ⟨f,hf⟩ := assign (s ∘ b)
    refine ⟨f,fun l hl => ?_⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
    exact hf i
  simpa [C,Finset.card_image_of_injective _ inj] using Sign.dim_le hC

/-- Lemma 35, both directions of the isometric dimension characterization. -/
theorem vc_realized (h : PolyBall u) :
    ∃ C : Finset J, C.card = Sign.vc (incidence u) ∧ LOne (fun i : ↥C => u i.val) := by
  obtain ⟨f,_⟩ := extend u (f := 0) (fun _ => by simp)
  have he : Sign.Shattered (incidence u) ∅ := fun _ => ⟨f,by simp⟩
  obtain ⟨C,hC,hcard⟩ := Sign.dim_attained ⟨_,he⟩
  exact ⟨C,hcard,shattered_one u h C hC⟩
end Ball

end TopologicalFLM
