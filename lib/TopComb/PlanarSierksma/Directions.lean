module

public import TopComb.PlanarSierksma.Support

/-! # Six directions about a point of depth three

In Lemma 3 of arXiv:2604.18485 each ray makes a positive turn of less
than a half circle to the next and the second next ray. Otherwise
omitting the common point and one other point gives a five-point hull
from which a line through the first ray separates the common point.
-/

@[expose] public section
noncomputable section
namespace TopComb.PlanarSierksma

open Finset Real

private def turn (q : Fin 6 → ℂ) (z : ℂ) (a b : Fin 6) :=
  (q b - z).arg - (q a - z).arg + if a ≤ b then 0 else 2 * π

private theorem area_turn (q : Fin 6 → ℂ) (z : ℂ) (a b : Fin 6) :
    area z (q a) (q b) = ‖q a - z‖ * ‖q b - z‖ * sin (turn q z a b) := by
  have h : sin (turn q z a b) = sin ((q b - z).arg - (q a - z).arg) := by
    unfold turn
    split <;> simp
  rw [h,Real.sin_sub,show _ * _ * (_ * _ - _ * _) =
    (‖q a - z‖ * cos (q a - z).arg) * (‖q b - z‖ * sin (q b - z).arg) -
    (‖q a - z‖ * sin (q a - z).arg) * (‖q b - z‖ * cos (q b - z).arg) from
    (by ring : ‖q a - z‖ * ‖q b - z‖ * (sin (q b - z).arg * cos (q a - z).arg -
      cos (q b - z).arg * sin (q a - z).arg) = _),
    Complex.norm_mul_cos_arg,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg,
    Complex.norm_mul_sin_arg]
  simp [area]

private theorem bounds {q : Fin 6 → ℂ} {z : ℂ}
    (h : Monotone fun i => (q i - z).arg) (a b : Fin 6) :
    0 ≤ turn q z a b ∧ turn q z a b ≤ 2 * π := by
  unfold turn
  split
  · rename_i hab
    have h' : (q a-z).arg ≤ (q b-z).arg := h hab
    constructor <;> linarith [Complex.arg_lt_arg_add_two_pi (q b-z) (q a-z)]
  · rename_i hab
    have h' : (q b-z).arg ≤ (q a-z).arg := h (le_of_not_ge hab)
    constructor <;> linarith [Complex.arg_lt_arg_add_two_pi (q a-z) (q b-z)]

private theorem turns {q : Fin 6 → ℂ} {z : ℂ}
    (h : Monotone fun i => (q i - z).arg) (a b c : Fin 6)
    (hb : b = a+1 ∨ b = a+2) (hc : c ≠ a) (hc' : c ≠ a+1) :
    turn q z a b ≤ turn q z a c := by
  have h₀ : ∀ a b c : Fin 6, b = a+1 ∨ b = a+2 → c ≠ a → c ≠ a+1 →
      (a ≤ b → a ≤ c → b ≤ c) ∧ (¬a ≤ b → ¬a ≤ c ∧ b ≤ c) := by decide
  obtain ⟨h₁,h₂⟩ := h₀ a b c hb hc hc'
  have h₃ (i j : Fin 6) (hij : i ≤ j) : (q i-z).arg ≤ (q j-z).arg := h hij
  unfold turn
  split_ifs with hab hac hac
  · linarith [h₃ b c (h₁ hab hac)]
  · linarith [Complex.arg_lt_arg_add_two_pi (q b-z) (q c-z)]
  · exact ((h₂ hab).1 hac).elim
  · linarith [h₃ b c (h₂ hab).2]

private theorem after_negative {q : Fin 6 → ℂ} {z : ℂ}
    (h : Monotone fun i => (q i - z).arg) (a b c : Fin 6)
    (hb : b = a+1 ∨ b = a+2) (hc : c ≠ a) (hc' : c ≠ a+1)
    (hneg : area z (q a) (q b) < 0) : area z (q a) (q c) ≤ 0 := by
  rw [area_turn] at hneg ⊢
  have ht : π < turn q z a b := by
    by_contra! ht'
    exact hneg.not_ge (mul_nonneg (by positivity)
      (sin_nonneg_of_nonneg_of_le_pi (bounds h a b).1 ht'))
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  have h₁ := turns h a b c hb hc hc'
  rw [← Real.sin_sub_two_pi]
  exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [(bounds h a c).2]) (by linarith)

/-- The first and second subsequent directions in cyclic order lie to
the left, in the first step of Lemma 3 of arXiv:2604.18485. -/
theorem next_left {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℂ} (hg : General p)
    {i : ι} (hz : p i ∈ core p) (e : Fin 6 ↪ ι) (hne : ∀ a, i ≠ e a)
    (hall : ∀ j, i ≠ j → ∃ a, e a = j)
    (h : Monotone fun a => (p (e a) - p i).arg)
    (a b : Fin 6) (hb : b = a+1 ∨ b = a+2) :
    0 < area (p i) (p (e a)) (p (e b)) := by
  have hab : a ≠ b :=
    (show ∀ a b : Fin 6, b = a+1 ∨ b = a+2 → a ≠ b by decide) a b hb
  by_contra! hneg
  have hn := hneg.lt_of_ne (hg.2 (hne a) (hne b) (e.injective.ne hab))
  have hm : p i ∈ ({p (e a)} : Set ℂ) := by
    refine restrict_area (a := p i) (b := p (e a)) (convex_singleton _)
      ?_ (mem_core hz (s := {i,e (a+1)}) (by simp [hne])) (area_self _ _)
    rintro _ ⟨j,hj,rfl⟩
    simp only [Set.mem_ofPred,mem_insert,mem_singleton,not_or] at hj
    obtain ⟨c,rfl⟩ := hall j (Ne.symm hj.1)
    by_cases he : c = a
    · simp [he]
    have hc := after_negative (q := p ∘ e) (z := p i) h a b c hb he
      (fun h' => hj.2 (congrArg e h')) hn
    exact ⟨hc,fun he' => (hg.2 (hne a) (hne c) (e.injective.ne (Ne.symm he)) he').elim⟩
  exact hne a (hg.1 hm)

end TopComb.PlanarSierksma
