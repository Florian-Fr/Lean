module

public import TopComb.LogPath.Sparse

/-!
# Routing by dyadic intervals

Lemma 4 of arXiv:2512.08652v2. At each scale remove at most one interval
from each end to reach multiples of the next power of two. This computes
the path from the two ends towards the middle.
-/

@[expose] public section

noncomputable section

open TopComb.PathResolution TopComb.BigradedReduction
open scoped Classical

namespace TopComb.LogPath

variable {I : Type} (A : Staircase I) (c : I)

/-- Number of binary digits, with one digit at zero. -/
def levels (k : ℕ) := Nat.log 2 k + 1

theorem levels_mono {i j : ℕ} (h : i ≤ j) : levels i ≤ levels j :=
  Nat.succ_le_succ (Nat.log_mono_right h)

/-- Index of the named generator, clipped to the last valid index. -/
def site (j : ℕ) : A.Gen :=
  ⟨c,⟨min j (A.last c),Nat.lt_succ_of_le (min_le_right _ _)⟩⟩

theorem site_eq (j : Fin (A.last c + 1)) : site A c j.val = ⟨c,j⟩ := by
  apply congrArg (Sigma.mk c)
  exact Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt))

theorem between {a b j : ℕ} {s : Grade} (ha : A.birth (site A c a) ≤ s)
    (hb : A.birth (site A c b) ≤ s) (h : a ≤ j) (h' : j ≤ b) :
    A.birth (site A c j) ≤ s :=
  ⟨((A.increasing c).monotone (show (site A c j).2 ≤ (site A c b).2 from
    min_le_min_right _ h')).trans hb.1,
    ((A.decreasing c).antitone (show (site A c a).2 ≤ (site A c j).2 from
    min_le_min_right _ h)).trans ha.2⟩

/-- Empty or single interval at scale `q`. -/
def step (q x y : ℕ) : Vec (Edge A) :=
  if x = y then 0 else
    if h : (x+1)*2^q ≤ A.last c then unit ⟨c,q,x,h⟩ else 0

theorem step_spec {q x y : ℕ} {s : Grade} (hl : x ≤ y) (hr : y ≤ x+1)
    (hf : y*2^q ≤ A.last c) (hx : A.birth (site A c (x*2^q)) ≤ s)
    (hy : A.birth (site A c (y*2^q)) ≤ s) :
    p₁ A (step A c q x y) = unit (site A c (x*2^q)) + unit (site A c (y*2^q)) ∧
      step A c q x y ∈ edges A (A.degree c) s ∧ size (step A c q x y) ≤ 1 := by
  by_cases he : x = y
  · subst y
    simp [step,twice,size]
  have hy' : y = x+1 := by omega
  subst y
  let e : Edge A := ⟨c,q,x,hf⟩
  have h₁ : site A c (x*2^q) = e.left := site_eq _ _ e.lo
  have h₂ : site A c ((x+1)*2^q) = e.right := site_eq _ _ e.hi
  rw [h₁] at hx
  rw [h₂] at hy
  rw [step,ite_eq_right he,dite_eq_left hf,h₁,h₂,p₁_unit,size_unit]
  exact ⟨rfl,unit_mem_piece rfl (sup_le hx hy),le_rfl⟩

/-- One call per binary digit. Each call emits at most two edges. -/
def route : ℕ → ℕ → ℕ → ℕ → Vec (Edge A)
  | 0, _, _, _ => 0
  | n+1, q, x, y =>
    if x = y then 0 else
      step A c q x (2*((x+1)/2)) +
        route n (q+1) ((x+1)/2) (y/2) + step A c q (2*(y/2)) y

theorem route_spec (n : ℕ) {q x y : ℕ} {s : Grade} (h : x ≤ y)
    (hn : y < 2^n) (hf : y*2^q ≤ A.last c) (hx : A.birth (site A c (x*2^q)) ≤ s)
    (hy : A.birth (site A c (y*2^q)) ≤ s) :
    p₁ A (route A c n q x y) = unit (site A c (x*2^q)) + unit (site A c (y*2^q)) ∧
      route A c n q x y ∈ edges A (A.degree c) s ∧ size (route A c n q x y) ≤ 2*n := by
  induction n generalizing q x y with
  | zero =>
    rw [pow_zero] at hn
    have : x = y := by omega
    simp [route,this,twice,size]
  | succ n ih =>
    rw [route]
    by_cases he : x = y
    · subst y
      simp [twice,size]
    rw [ite_eq_right he]
    let a := (x+1)/2
    let b := y/2
    have ha : x ≤ 2*a := by unfold a; omega
    have hb : 2*b ≤ y := by unfold b; omega
    have hab : a ≤ b := by unfold a b; omega
    have h' (i : ℕ) (hi : x ≤ i) (hi' : i ≤ y) : A.birth (site A c (i*2^q)) ≤ s :=
      between A c hx hy (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_right _ hi')
    have ha' := h' (2*a) ha (by omega)
    have hb' := h' (2*b) (by omega) hb
    have hfa : 2*a*2^q ≤ A.last c := (Nat.mul_le_mul_right _ (by omega : 2*a ≤ y)).trans hf
    have hfb : 2*b*2^q ≤ A.last c := (Nat.mul_le_mul_right _ hb).trans hf
    obtain ⟨hl,hl',hls⟩ := step_spec A c ha (by unfold a; omega) hfa hx ha'
    obtain ⟨hr,hr',hrs⟩ := step_spec A c hb (by unfold b; omega) hf hb' hy
    rw [double_start] at ha' hl
    rw [double_start] at hb' hr hfb
    rw [pow_succ] at hn
    obtain ⟨hm,hm',hms⟩ := ih hab (by unfold b; omega) hfb ha' hb'
    refine ⟨?_,Submodule.add_mem _ (Submodule.add_mem _ hl' hm') hr',?_⟩
    · rw [map_add,map_add,hl,hm,hr,← add_assoc _ (unit (site A c (a*2^(q+1)))),
        twice_right,← add_assoc,twice_right]
    · refine (size_add _ _).trans (Nat.add_le_add ((size_add _ _).trans
        (Nat.add_le_add hls hms)) hrs) |>.trans ?_
      omega

/-- A path in either direction. -/
def path (x y : Fin (A.last c + 1)) : Vec (Edge A) :=
  route A c (levels (A.last c + 1)) 0 (min x.val y.val) (max x.val y.val)

/-- **Lemma 4.** A path stays in the coordinatewise join of the two birth grades. -/
theorem path_spec (x y : Fin (A.last c + 1)) {s : Grade}
    (hx : A.grade c x ≤ s) (hy : A.grade c y ≤ s) :
    p₁ A (path A c x y) = unit ⟨c,x⟩ + unit ⟨c,y⟩ ∧
      path A c x y ∈ edges A (A.degree c) s ∧
      size (path A c x y) ≤ 2 * levels (A.last c+1) := by
  have h (a b : Fin (A.last c+1)) (hab : a.val ≤ b.val)
      (ha : A.grade c a ≤ s) (hb : A.grade c b ≤ s) :=
    route_spec A c (levels (A.last c+1)) (q := 0) (s := s) hab
      (b.isLt.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _))
      (by simpa using Nat.le_of_lt_succ b.isLt)
      (by rw [pow_zero,mul_one,site_eq]; exact ha) (by rw [pow_zero,mul_one,site_eq]; exact hb)
  unfold path
  rcases le_total x.val y.val with hxy | hyx
  · rw [min_eq_left hxy,max_eq_right hxy]
    simpa only [pow_zero,mul_one,site_eq] using h x y hxy hx hy
  · rw [min_eq_right hyx,max_eq_left hyx,add_comm (unit _)]
    simpa only [pow_zero,mul_one,site_eq] using h y x hyx hy hx

end TopComb.LogPath
